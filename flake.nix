{
  description = "lambda-hdl: Clean-sheet formally verified deep-embedded Lean 4 HDL with Guarded Atomic Rules, Vec/BRAM/Hierarchy, and CIRCT/FIRRTL backend";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { self, nixpkgs }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "x86_64-darwin" "aarch64-darwin" ];
      forAllSystems = f:
        nixpkgs.lib.genAttrs systems (system: f { pkgs = import nixpkgs { inherit system; }; });
    in {
      devShells = forAllSystems ({ pkgs }:
        let
          leanRelease =
            let
              sys = pkgs.stdenv.hostPlatform.system;
              asset = {
                "x86_64-linux" = {
                  name = "linux";
                  sha256 = "0l0vjmyvnzv3hm2wj3vxqdhz9pr4l557188ilpxydfmllric1map";
                };
              }.${sys} or (throw "Unsupported system ${sys}");
            in pkgs.stdenv.mkDerivation {
              pname = "lean4-release";
              version = "4.32.1";
              src = pkgs.fetchurl {
                url = "https://github.com/leanprover/lean4/releases/download/v4.32.1/lean-4.32.1-${asset.name}.tar.zst";
                sha256 = asset.sha256;
              };
              nativeBuildInputs = [ pkgs.zstd ]
                ++ pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.autoPatchelfHook ];
              buildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.stdenv.cc.cc.lib pkgs.zlib ];
              autoPatchelfIgnoreMissingDeps = true;
              dontConfigure = true;
              dontBuild = true;
              dontStrip = true;
              dontFixup = pkgs.stdenv.hostPlatform.isDarwin;
              unpackPhase = "tar --zstd -xf $src";
              installPhase = "mkdir -p $out && cp -R lean-4.32.1-${asset.name}/. $out/";
            };

          cli = pkgs.python3Packages.buildPythonApplication {
            pname = "lambdahdl-cli";
            version = "0.1.0";
            pyproject = true;
            src = pkgs.lib.fileset.toSource {
              root = ./.;
              fileset = pkgs.lib.fileset.union ./pyproject.toml ./scripts/lambdahdl_cli;
            };
            build-system = [ pkgs.python3Packages.setuptools ];
            pythonImportsCheck = [ "lambdahdl_cli.cli" ];
          };
          basePackages = with pkgs; [
            cli
            leanRelease
            circt       # firtool 1.163.0 + arcilator: industrial FIRRTL -> SV / LLVM-JIT
            verilator
            iverilog
            yosys
            nextpnr
            trellis     # Project Trellis (`ecppack`) for flashable Lattice ECP5-85F `.bit` bitstreams!
            z3          # SMT-LIB2 solver for live BMC & Unbounded k-Induction proofs!
            clang
            gcc
            gnumake
            git
            # Python + cocotb 2.x for the Tiny Tapeout testbench (`make tt`), PyYAML for info.yaml checks
            (python3.withPackages (ps: with ps; [ cocotb pytest pyyaml ]))
          ];
          # Open-source sky130 ASIC hardening (`nix develop .#asic --command make asic`). Kept out of
          # the default shell so the main CI does not download OpenROAD / KLayout / Magic.
          asicPackages = with pkgs; [
            librelane   # LibreLane 3: wraps the OpenROAD / Yosys / Magic / Netgen / KLayout below
            openroad
            klayout
            magic-vlsi
            netgen-vlsi
            curl        # pinned, sha256-verified PDK download (scripts/asic/fetch_pdk.sh)
            zstd
          ];
        in {
          default = pkgs.mkShell {
            packages = basePackages;
          };
          asic = pkgs.mkShell {
            packages = basePackages ++ asicPackages;
          };
        });
    };
}

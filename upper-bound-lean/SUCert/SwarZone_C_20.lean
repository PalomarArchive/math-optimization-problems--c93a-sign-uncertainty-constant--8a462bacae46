module

public import SUCert.SwarChunk
public import SUCert.SwarBase
import SUCert.SwarFt_B_9_0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

def zone_C_20_bs : List (Nat × Nat) := [
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0),
  (0, 0)
]
def zone_C_20_fs : List (List (Nat × Nat) × List (Nat × Nat)) := [

]
def z_C_20_tf : Nat := 0x7acbcbff1715
theorem z_C_20_tf_eq : z_C_20_tf = sliceL 80 2048 1 tf_zoneC := by decide +kernel
theorem zone_C_20_ok :
    checkZoneShard 80 (laneMask 80) 22706439838038334406720595948 8 1 zone_C_20_bs z_C_20_tf zone_C_20_fs = true := by decide +kernel
end SignUnc.Swar

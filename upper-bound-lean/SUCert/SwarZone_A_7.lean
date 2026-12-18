module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_7_d
import SUCert.SwarZone_A_7_q0
import SUCert.SwarZone_A_7_q1
import SUCert.SwarZone_A_7_q2
import SUCert.SwarZone_A_7_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_7_ok :
    checkZoneShard 80 (laneMask 80) 188647717088654722349937104022460 8 256 zone_A_7_bs 0 zone_A_7_fs = true := by
  have h2 := checkZoneShard_add_from 80 (laneMask 80) 188647717088654722349937104022460 8 128 64 64 zone_A_7_bs 0 zone_A_7_fs zone_A_7_q2 zone_A_7_q3
  have h1 := checkZoneShard_add_from 80 (laneMask 80) 188647717088654722349937104022460 8 64 64 128 zone_A_7_bs 0 zone_A_7_fs zone_A_7_q1 h2
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 188647717088654722349937104022460 8 0 64 192 zone_A_7_bs 0 zone_A_7_fs zone_A_7_q0 h1
  exact checkZoneShard_of_from0 80 (laneMask 80) 188647717088654722349937104022460 8 256 zone_A_7_bs 0 zone_A_7_fs h0
end SignUnc.Swar

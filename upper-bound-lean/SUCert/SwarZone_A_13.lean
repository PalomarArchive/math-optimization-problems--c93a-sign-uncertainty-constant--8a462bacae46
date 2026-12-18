module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_13_d
import SUCert.SwarZone_A_13_q0
import SUCert.SwarZone_A_13_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_13_ok :
    checkZoneShard 80 (laneMask 80) 109384480893063666928274713784854 8 256 zone_A_13_bs 0 zone_A_13_fs = true := by
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 109384480893063666928274713784854 8 0 128 128 zone_A_13_bs 0 zone_A_13_fs zone_A_13_q0 zone_A_13_q1
  exact checkZoneShard_of_from0 80 (laneMask 80) 109384480893063666928274713784854 8 256 zone_A_13_bs 0 zone_A_13_fs h0
end SignUnc.Swar

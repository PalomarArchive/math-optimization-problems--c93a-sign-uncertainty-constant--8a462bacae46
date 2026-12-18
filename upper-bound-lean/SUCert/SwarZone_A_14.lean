module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_14_d
import SUCert.SwarZone_A_14_q0
import SUCert.SwarZone_A_14_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_14_ok :
    checkZoneShard 80 (laneMask 80) 109384479963560966854538319316583 8 256 zone_A_14_bs 0 zone_A_14_fs = true := by
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 109384479963560966854538319316583 8 0 128 128 zone_A_14_bs 0 zone_A_14_fs zone_A_14_q0 zone_A_14_q1
  exact checkZoneShard_of_from0 80 (laneMask 80) 109384479963560966854538319316583 8 256 zone_A_14_bs 0 zone_A_14_fs h0
end SignUnc.Swar

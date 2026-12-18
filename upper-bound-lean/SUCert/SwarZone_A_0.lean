module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_0_d
import SUCert.SwarZone_A_0_q0
import SUCert.SwarZone_A_0_q1
import SUCert.SwarZone_A_0_q2
import SUCert.SwarZone_A_0_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_0_ok :
    checkZoneShard 80 (laneMask 80) 248685658802140486334852373581489 8 229 zone_A_0_bs 0 zone_A_0_fs = true := by
  have h2 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 115 57 57 zone_A_0_bs 0 zone_A_0_fs zone_A_0_q2 zone_A_0_q3
  have h1 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 58 57 114 zone_A_0_bs 0 zone_A_0_fs zone_A_0_q1 h2
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 0 58 171 zone_A_0_bs 0 zone_A_0_fs zone_A_0_q0 h1
  exact checkZoneShard_of_from0 80 (laneMask 80) 248685658802140486334852373581489 8 229 zone_A_0_bs 0 zone_A_0_fs h0
end SignUnc.Swar

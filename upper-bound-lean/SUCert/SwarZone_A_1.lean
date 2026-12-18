module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_1_d
import SUCert.SwarZone_A_1_q0
import SUCert.SwarZone_A_1_q1
import SUCert.SwarZone_A_1_q2
import SUCert.SwarZone_A_1_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_1_ok :
    checkZoneShard 80 (laneMask 80) 248685658802140486334852373581489 8 256 zone_A_1_bs 0 zone_A_1_fs = true := by
  have h2 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 128 64 64 zone_A_1_bs 0 zone_A_1_fs zone_A_1_q2 zone_A_1_q3
  have h1 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 64 64 128 zone_A_1_bs 0 zone_A_1_fs zone_A_1_q1 h2
  have h0 := checkZoneShard_add_from 80 (laneMask 80) 248685658802140486334852373581489 8 0 64 192 zone_A_1_bs 0 zone_A_1_fs zone_A_1_q0 h1
  exact checkZoneShard_of_from0 80 (laneMask 80) 248685658802140486334852373581489 8 256 zone_A_1_bs 0 zone_A_1_fs h0
end SignUnc.Swar

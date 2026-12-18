module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_1_d
import SUCert.SwarZone_A_3_q2

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_1_q3 :
    checkZoneShard 80 (laneMask 80) 248685658802140486334852373581489 8 64 (shiftBs (192 * 80) zone_A_1_bs) (0 >>> (192 * 80)) (shiftFs (192 * 80) zone_A_1_fs) = true := by decide +kernel

end SignUnc.Swar

module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_0_d
import SUCert.SwarZone_A_0_q0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_0_q2 :
    checkZoneShard 80 (laneMask 80) 248685658802140486334852373581489 8 57 (shiftBs (115 * 80) zone_A_0_bs) (0 >>> (115 * 80)) (shiftFs (115 * 80) zone_A_0_fs) = true := by decide +kernel

end SignUnc.Swar

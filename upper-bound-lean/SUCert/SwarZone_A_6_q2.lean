module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_6_d
import SUCert.SwarZone_A_6_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_6_q2 :
    checkZoneShard 80 (laneMask 80) 188647718413070558850266320304524 8 64 (shiftBs (128 * 80) zone_A_6_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_6_fs) = true := by decide +kernel

end SignUnc.Swar

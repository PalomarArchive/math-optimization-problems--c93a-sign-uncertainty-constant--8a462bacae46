module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_9_d
import SUCert.SwarZone_A_3_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_9_q1 :
    checkZoneShard 80 (laneMask 80) 143543487370253150656290915035116 8 128 (shiftBs (128 * 80) zone_A_9_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_9_fs) = true := by decide +kernel

end SignUnc.Swar

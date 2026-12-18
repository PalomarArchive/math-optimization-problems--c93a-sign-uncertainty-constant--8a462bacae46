module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_10_d
import SUCert.SwarZone_A_8_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_10_q1 :
    checkZoneShard 80 (laneMask 80) 143543486708252704755821916331124 8 128 (shiftBs (128 * 80) zone_A_10_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_10_fs) = true := by decide +kernel

end SignUnc.Swar

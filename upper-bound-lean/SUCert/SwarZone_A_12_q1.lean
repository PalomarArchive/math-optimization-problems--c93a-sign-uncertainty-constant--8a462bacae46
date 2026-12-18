module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_12_d
import SUCert.SwarZone_A_11_q1

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_12_q1 :
    checkZoneShard 80 (laneMask 80) 109384666928695491847507938628595 8 128 (shiftBs (128 * 80) zone_A_12_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_12_fs) = true := by decide +kernel

end SignUnc.Swar

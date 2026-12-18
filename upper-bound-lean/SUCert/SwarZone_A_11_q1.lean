module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_11_d
import SUCert.SwarZone_A_1_q3

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_11_q1 :
    checkZoneShard 80 (laneMask 80) 109409788837491931900622537294185 8 128 (shiftBs (128 * 80) zone_A_11_bs) (0 >>> (128 * 80)) (shiftFs (128 * 80) zone_A_11_fs) = true := by decide +kernel

end SignUnc.Swar

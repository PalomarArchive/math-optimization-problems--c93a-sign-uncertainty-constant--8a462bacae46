module

public import SUCert.SwarChunk
public import SUCert.SwarZone_A_7_d
import SUCert.SwarZone_A_9_q0

@[expose] public section

noncomputable section

namespace SignUnc.Swar

theorem zone_A_7_q3 :
    checkZoneShard 80 (laneMask 80) 188647717088654722349937104022460 8 64 (shiftBs (192 * 80) zone_A_7_bs) (0 >>> (192 * 80)) (shiftFs (192 * 80) zone_A_7_fs) = true := by decide +kernel

end SignUnc.Swar

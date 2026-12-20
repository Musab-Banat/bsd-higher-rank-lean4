import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart3CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kur_709a1_p5_nu1a : kuriharaNu1Zero 709 p1At_709a1 invAt_709a1 5 71 7 = true := rfl
theorem kur_709a1_p5_s1 :
    kurSumRows 709 p1At_709a1 invAt_709a1 5 71 7 101 2 2627 4545 0 35 0 0 = (1554931144, 15550130) := rfl
end
end BSDRank2

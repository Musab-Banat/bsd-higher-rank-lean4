import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart2CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kur_563a1_p7_nu1a : kuriharaNu1Zero 563 p1At_563a1 invAt_563a1 7 29 2 = true := rfl
theorem kur_563a1_p7_s1 :
    kurSumRows 563 p1At_563a1 invAt_563a1 7 29 2 281 3 3654 4496 0 14 0 0 = (2281863026, 22818378) := rfl
end
end BSDRank2

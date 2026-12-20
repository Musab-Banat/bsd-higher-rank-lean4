import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart1CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kuriharaOrd2_433a1_p7 : checkKuriharaOrd2 433 p1At_433a1 invAt_433a1 7 29 2 113 3 6 = true := rfl
end
end BSDRank2

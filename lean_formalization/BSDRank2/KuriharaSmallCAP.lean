import BSDRank2.KuriharaCoreCAP
import BSDRank2.ManinPart2CAP
import BSDRank2.ManinPart3CAP
import BSDRank2.ManinPart4CAP

namespace BSDRank2
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section
theorem kuriharaOrd2_571b1_p5 : checkKuriharaOrd2 571 p1At_571b1 invAt_571b1 5 11 2 41 6 1 = true := rfl
theorem kuriharaOrd2_643a1_p5 : checkKuriharaOrd2 643 p1At_643a1 invAt_643a1 5 31 3 41 6 3 = true := rfl
theorem kuriharaOrd2_997c1_p5 : checkKuriharaOrd2 997 p1At_997c1 invAt_997c1 5 31 3 101 2 1 = true := rfl
end
end BSDRank2

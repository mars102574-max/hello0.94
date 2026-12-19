import Joins.G81
import Direct300.Search

namespace Direct300.S8042
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27738363936 27741658254 93627815455 93639459404

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8042

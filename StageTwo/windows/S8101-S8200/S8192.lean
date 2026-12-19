import Joins.G82
import Direct300.Search

namespace Direct300.S8192
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28232316126 28235607829 95374407864 95386051817

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8192

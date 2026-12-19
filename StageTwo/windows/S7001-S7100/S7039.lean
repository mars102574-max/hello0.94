import Joins.G71
import Direct300.Search

namespace Direct300.S7039
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24424864715 24428178012 81948934200 81960578151

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7039

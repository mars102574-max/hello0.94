import Joins.G73
import Direct300.Search

namespace Direct300.S7299
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25285645450 25288953558 84976361047 84988004996

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7299

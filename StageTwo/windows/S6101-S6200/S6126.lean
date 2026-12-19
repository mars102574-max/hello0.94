import Joins.G62
import Direct300.Search

namespace Direct300.S6126
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21390904967 21394238284 71318008395 71329652343

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6126

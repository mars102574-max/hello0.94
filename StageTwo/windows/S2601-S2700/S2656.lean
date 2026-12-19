import Joins.G27
import Direct300.Search

namespace Direct300.S2656
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9638355848 9641815100 30911686018 30923331027

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2656

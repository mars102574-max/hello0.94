import Joins.G59
import Direct300.Search

namespace Direct300.S5839
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20433247874 20436588161 67976194916 67987838864

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5839

import Joins.G07
import Direct300.Search

namespace Direct300.S0611
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2380639911 2384339797 7105243946 7116875916

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0611

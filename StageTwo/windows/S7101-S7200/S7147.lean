import Joins.G72
import Direct300.Search

namespace Direct300.S7147
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24782583773 24785894889 83206480737 83218124685

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7147

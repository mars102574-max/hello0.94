import Joins.G67
import Direct300.Search

namespace Direct300.S6685
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23250654945 23253975651 77826976110 77838620062

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6685

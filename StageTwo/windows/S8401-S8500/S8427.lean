import Joins.G85
import Direct300.Search

namespace Direct300.S8427
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29005396241 29008683947 98110735978 98122379925

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8427

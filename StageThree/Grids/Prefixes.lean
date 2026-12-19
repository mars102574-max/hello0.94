import Direct300.Verified
import Psi094.EM.Complete16384
import Psi094.Final.GridProof

/-! Reuse the exact eight prefixes of the certified Direct300 table.
The bands ending at 10^14 and 10^15 share p15. -/
namespace StageThree.Grids
open Direct300 Direct300.Verified
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 2000000

def p11 : Pages rows.p11 := part11_pages
def p12 : Pages rows.p12 := Pages.join p11 part12_pages
def p13 : Pages rows.p13 := Pages.join p12 part13_pages
def p15 : Pages rows.p15 := Pages.join p13 part15_pages
def p16 : Pages rows.p16 := Pages.join p15 part16_pages
def p17 : Pages rows.p17 := Pages.join p16 part17_pages
def p18 : Pages rows.p18 := Pages.join p17 part18_pages
def p19 : Pages rows.p19 := Pages.join p18 part19_pages

end StageThree.Grids

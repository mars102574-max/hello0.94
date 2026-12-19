import Direct300.Schedule

namespace Direct300.S4733

def slice : Slice := ⟨16722465920, 16725837050, 55097986872, 55109630820, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210696 := by decide +kernel

def plan : Schedule 16722465920 16725837050 55097986872 55109630820 :=
  .leaf slice bounds.1

end Direct300.S4733

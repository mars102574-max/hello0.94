import Direct300.Schedule

namespace Direct300.S2232

def slice : Slice := ⟨8166009993, 8169496565, 25974202021, 25985847029, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217911 := by decide +kernel

def plan : Schedule 8166009993 8169496565 25974202021 25985847029 :=
  .leaf slice bounds.1

end Direct300.S2232

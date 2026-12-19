import Direct300.Schedule

namespace Direct300.S0547

def slice : Slice := ⟨2143217568, 2146937220, 6360797888, 6372429858, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 232479 := by decide +kernel

def plan : Schedule 2143217568 2146937220 6360797888 6372429858 :=
  .leaf slice bounds.1

end Direct300.S0547

import Direct300.Schedule

namespace Direct300.S4537

def slice : Slice := ⟨16061110560, 16064487969, 52815772790, 52827416737, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 211089 := by decide +kernel

def plan : Schedule 16061110560 16064487969 52815772790 52827416737 :=
  .leaf slice bounds.1

end Direct300.S4537

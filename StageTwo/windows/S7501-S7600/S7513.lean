import Direct300.Schedule

namespace Direct300.S7513

def slice : Slice := ⟨25993139197, 25996443182, 87468166221, 87479810168, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206500 := by decide +kernel

def plan : Schedule 25993139197 25996443182 87468166221 87479810168 :=
  .leaf slice bounds.1

end Direct300.S7513

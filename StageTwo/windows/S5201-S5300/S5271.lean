import Direct300.Schedule

namespace Direct300.S5271

def slice : Slice := ⟨18531786718, 18535141966, 61362431653, 61374075600, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209703 := by decide +kernel

def plan : Schedule 18531786718 18535141966 61362431653 61374075600 :=
  .leaf slice bounds.1

end Direct300.S5271

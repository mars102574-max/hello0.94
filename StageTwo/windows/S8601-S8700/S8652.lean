import Direct300.Schedule

namespace Direct300.S8652

def slice : Slice := ⟨29744712205, 29747996197, 100730624593, 100742268541, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205250 := by decide +kernel

def plan : Schedule 29744712205 29747996197 100730624593 100742268541 :=
  .leaf slice bounds.1

end Direct300.S8652

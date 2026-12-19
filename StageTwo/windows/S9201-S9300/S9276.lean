import Direct300.Schedule

namespace Direct300.S9276

def slice : Slice := ⟨31790839479, 31794113694, 107996449023, 108008092971, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204639 := by decide +kernel

def plan : Schedule 31790839479 31794113694 107996449023 108008092971 :=
  .leaf slice bounds.1

end Direct300.S9276

import Direct300.Schedule

namespace Direct300.S9330

def slice : Slice := ⟨31967625555, 31970898958, 108625222290, 108636866239, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204588 := by decide +kernel

def plan : Schedule 31967625555 31970898958 108625222290 108636866239 :=
  .leaf slice bounds.1

end Direct300.S9330

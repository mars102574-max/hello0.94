import Direct300.Schedule

namespace Direct300.S0031

def slice : Slice := ⟨139141406, 143482270, 352396814, 364092250, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 271304 := by decide +kernel

def plan : Schedule 139141406 143482270 352396814 364092250 :=
  .leaf slice bounds.1

end Direct300.S0031

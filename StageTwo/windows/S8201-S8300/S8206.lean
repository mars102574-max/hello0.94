import Direct300.Schedule

namespace Direct300.S8206

def slice : Slice := ⟨28278398387, 28281689848, 95537423157, 95549067107, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205717 := by decide +kernel

def plan : Schedule 28278398387 28281689848 95537423157 95549067107 :=
  .leaf slice bounds.1

end Direct300.S8206

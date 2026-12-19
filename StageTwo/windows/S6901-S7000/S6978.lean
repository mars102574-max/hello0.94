import Direct300.Schedule

namespace Direct300.S6978

def slice : Slice := ⟨24222715021, 24226029565, 81238653286, 81250297236, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207159 := by decide +kernel

def plan : Schedule 24222715021 24226029565 81238653286 81250297236 :=
  .leaf slice bounds.1

end Direct300.S6978

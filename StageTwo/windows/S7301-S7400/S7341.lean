import Direct300.Schedule

namespace Direct300.S7341

def slice : Slice := ⟨25424569167, 25427876456, 85465406922, 85477050872, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206706 := by decide +kernel

def plan : Schedule 25424569167 25427876456 85465406922 85477050872 :=
  .leaf slice bounds.1

end Direct300.S7341

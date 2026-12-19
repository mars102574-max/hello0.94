import Direct300.Schedule

namespace Direct300.S8618

def slice : Slice := ⟨29633046772, 29636331319, 100334730312, 100346374262, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205285 := by decide +kernel

def plan : Schedule 29633046772 29636331319 100334730312 100346374262 :=
  .leaf slice bounds.1

end Direct300.S8618

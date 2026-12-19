import Direct300.Schedule

namespace Direct300.S6617

def slice : Slice := ⟨23024796304, 23028118481, 77035187553, 77046831501, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207637 := by decide +kernel

def plan : Schedule 23024796304 23028118481 77035187553 77046831501 :=
  .leaf slice bounds.1

end Direct300.S6617

import Direct300.Schedule

namespace Direct300.S2798

def slice : Slice := ⟨10128993229, 10132444381, 32565277357, 32576922365, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215697 := by decide +kernel

def plan : Schedule 10128993229 10132444381 32565277357 32576922365 :=
  .leaf slice bounds.1

end Direct300.S2798

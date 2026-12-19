import Direct300.Schedule

namespace Direct300.S8198

def slice : Slice := ⟨28252066081, 28255357680, 95444271563, 95455915514, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205725 := by decide +kernel

def plan : Schedule 28252066081 28255357680 95444271563 95455915514 :=
  .leaf slice bounds.1

end Direct300.S8198

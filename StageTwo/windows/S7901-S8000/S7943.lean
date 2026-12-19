import Direct300.Schedule

namespace Direct300.S7943

def slice : Slice := ⟨27412138835, 27415434909, 92475064465, 92486708415, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206005 := by decide +kernel

def plan : Schedule 27412138835 27415434909 92475064465 92486708415 :=
  .leaf slice bounds.1

end Direct300.S7943

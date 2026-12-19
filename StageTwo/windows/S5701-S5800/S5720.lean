import Direct300.Schedule

namespace Direct300.S5720

def slice : Slice := ⟨20035574351, 20038917639, 66590564934, 66602208885, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208956 := by decide +kernel

def plan : Schedule 20035574351 20038917639 66590564934 66602208885 :=
  .leaf slice bounds.1

end Direct300.S5720

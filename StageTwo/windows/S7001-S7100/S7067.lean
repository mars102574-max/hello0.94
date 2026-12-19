import Direct300.Schedule

namespace Direct300.S7067

def slice : Slice := ⟨24517629333, 24520942061, 82274964784, 82286608735, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207046 := by decide +kernel

def plan : Schedule 24517629333 24520942061 82274964784 82286608735 :=
  .leaf slice bounds.1

end Direct300.S7067

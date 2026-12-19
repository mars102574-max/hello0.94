import Direct300.Schedule

namespace Direct300.S9002

def slice : Slice := ⟨30893129759, 30896408177, 104806006885, 104817650835, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204902 := by decide +kernel

def plan : Schedule 30893129759 30896408177 104806006885 104817650835 :=
  .leaf slice bounds.1

end Direct300.S9002

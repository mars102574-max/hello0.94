import Direct300.Schedule

namespace Direct300.S6352

def slice : Slice := ⟨22143640901, 22146968975, 73949540959, 73961184909, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208005 := by decide +kernel

def plan : Schedule 22143640901 22146968975 73949540959 73961184909 :=
  .leaf slice bounds.1

end Direct300.S6352

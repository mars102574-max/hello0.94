import Direct300.Schedule

namespace Direct300.S3736

def slice : Slice := ⟨13344335249, 13347742107, 43488296199, 43499941209, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212929 := by decide +kernel

def plan : Schedule 13344335249 13347742107 43488296199 43499941209 :=
  .leaf slice bounds.1

end Direct300.S3736

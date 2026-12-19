import Direct300.Schedule

namespace Direct300.S3759

def slice : Slice := ⟨13422682757, 13426088687, 43756131416, 43767776426, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212871 := by decide +kernel

def plan : Schedule 13422682757 13426088687 43756131416 43767776426 :=
  .leaf slice bounds.1

end Direct300.S3759

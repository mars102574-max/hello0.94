import Direct300.Schedule

namespace Direct300.S3641

def slice : Slice := ⟨13020497367, 13023908125, 42382020306, 42393665312, 11645006⟩

theorem bounds : slice.Valid ∧ slice.pages = 213173 := by decide +kernel

def plan : Schedule 13020497367 13023908125 42382020306 42393665312 :=
  .leaf slice bounds.1

end Direct300.S3641

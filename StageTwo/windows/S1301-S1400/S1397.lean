import Direct300.Schedule

namespace Direct300.S1397

def slice : Slice := ⟨5225739757, 5229302082, 16250619147, 16262264157, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222646 := by decide +kernel

def plan : Schedule 5225739757 5229302082 16250619147 16262264157 :=
  .leaf slice bounds.1

end Direct300.S1397

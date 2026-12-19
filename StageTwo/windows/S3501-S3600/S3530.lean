import Direct300.Schedule

namespace Direct300.S3530

def slice : Slice := ⟨12641641351, 12645056811, 41089424256, 41101069267, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213467 := by decide +kernel

def plan : Schedule 12641641351 12645056811 41089424256 41101069267 :=
  .leaf slice bounds.1

end Direct300.S3530

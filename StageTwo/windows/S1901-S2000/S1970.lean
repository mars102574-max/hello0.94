import Direct300.Schedule

namespace Direct300.S1970

def slice : Slice := ⟨7249973363, 7253479812, 22923209547, 22934854559, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219154 := by decide +kernel

def plan : Schedule 7249973363 7253479812 22923209547 22934854559 :=
  .leaf slice bounds.1

end Direct300.S1970

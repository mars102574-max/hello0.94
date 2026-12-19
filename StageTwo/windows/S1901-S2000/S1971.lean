import Direct300.Schedule

namespace Direct300.S1971

def slice : Slice := ⟨7253479812, 7256986179, 22934854559, 22946499569, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 219148 := by decide +kernel

def plan : Schedule 7253479812 7256986179 22934854559 22946499569 :=
  .leaf slice bounds.1

end Direct300.S1971

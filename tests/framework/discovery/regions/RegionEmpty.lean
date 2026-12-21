import RegionNullable
import RegionFlag
import RegionReverse
import RegionPartition
import RegionRemove
import RegionFill
import RegionFrame
import RegionVariation

namespace RegionEmpty
set_option maxHeartbeats 1000000

cpp_region_empty Demo.Infer.Flag as forFlag
cpp_region_empty Demo.Transfer.Infer.Reverse as forReverse
cpp_region_empty Demo.Transfer.Infer.Partition as forPartition
cpp_region_empty Demo.Transfer.Infer.Remove as forRemove
cpp_region_empty Demo.Transfer.Infer.Fill as forFill
cpp_region_empty Demo.Infer.Frame as forFrame
cpp_region_empty Demo.Variation as forVariation

#print axioms forFlag
#print axioms forReverse
#print axioms forPartition
#print axioms forRemove
#print axioms forFill
#print axioms forFrame
#print axioms forVariation

end RegionEmpty

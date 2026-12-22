cmake_minimum_required(VERSION 3.18)
project(power LANGUAGES CXX)

add_executable(power main.cpp)
target_compile_features(power PRIVATE cxx_std_20)
target_include_directories(power PRIVATE .)
target_compile_definitions(power PRIVATE NDEBUG)
